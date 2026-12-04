import Main_ColoredSlotIndicators
import Main_ColoredHistogramLaw
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger

def orientedWord (s:Nat) (u v:Option Nat):Column:=
  u.toList.map (fun j=>(j,1))++v.toList.map (fun j=>(s+j,1))

theorem oriented_count (s k:Nat) (small:k<s) (u v:Option Nat) (left:∀ i,u=some i→i<s) (rev:Bool):
    incidence (if rev then s+k else k) (orientedWord s u v)=
      if (if rev then v else u)=some k then 1 else 0:=by
  cases u with
  | none=>cases v with
    | none=>cases rev <;> simp [orientedWord,incidence]
    | some b=>cases rev <;> simp [orientedWord,incidence,show s+b≠k by omega]
  | some a=>
    have lim:=left a rfl
    have neq:a≠s+k:=by omega
    cases v with
    | none=>cases rev <;> simp [orientedWord,incidence,neq]
    | some b=>cases rev <;> simp [orientedWord,incidence,neq,show s+b≠k by omega]

def Stage.draw (g:Stage) (a:ColourSix) (rev:Bool):Option (Nat×Nat):=
  match g with
  | .noRoot=>shape0.ownerOf 0 3 (inducedColours a (leftRight 0 3 rev))
  | .pairRoot=>shape2.ownerOf 2 2 (inducedColours a (leftRight 2 2 rev))
  | .fourRoot=>shape4.ownerOf 4 1 (inducedColours a (leftRight 4 1 rev))

def Stage.atDraw (g:Stage) (a:ColourSix) (rev:Bool):Option Nat:=
  g.shape.positionOf (g.draw a false) (g.draw a true) rev

theorem Stage.eligible (t:Stage) (a:ColourSix) (rev:Bool):ownerFits t.shape (t.draw a rev):=by
  cases t with
  | noRoot=>exact draw_admitted shape0 0 3 a rev
  | pairRoot=>exact draw_admitted shape2 2 2 a rev
  | fourRoot=>exact draw_admitted shape4 4 1 a rev

theorem stage_label (s:Shape) (k m:Nat) (a:ColourData (k+(m+m))) (stride:Nat):
    s.observed k m a stride=orientedWord stride (s.bucket k m a false) (s.bucket k m a true):=rfl

theorem gram_labels (a:ColourSix):
    gramAtlas.labelled a=orientedWord gramAtlas.factors.size (Stage.noRoot.atDraw a false) (Stage.noRoot.atDraw a true)++
      orientedWord gramAtlas.factors.size (Stage.pairRoot.atDraw a false) (Stage.pairRoot.atDraw a true)++
      orientedWord gramAtlas.factors.size (Stage.fourRoot.atDraw a false) (Stage.fourRoot.atDraw a true):=by
  change shape0.observed 0 3 a _++shape2.observed 2 2 a _++shape4.observed 4 1 a _=_
  simp only [stage_label,position_on_draw]
  rfl

theorem stage_count (s:GramSlot) (used:s∈rawSlots) (i j:Fin s.width) (order:i≤j) (t:Stage) (a:ColourSix) (rev:Bool):
    incidence (if rev then gramAtlas.factors.size+s.coord i j else s.coord i j)
      (orientedWord gramAtlas.factors.size (t.atDraw a false) (t.atDraw a true))=
    if t=s.stage ∧ (if rev then t.draw a true else t.draw a false)=some (s.block,i.val) ∧
        (if rev then t.draw a false else t.draw a true)=some (s.block,j.val) then 1 else 0:=by
  have pos:∀ p,t.atDraw a false=some p→p<gramAtlas.factors.size:=position_range t _ _ (t.eligible a false) (t.eligible a true) false
  rw [oriented_count _ _ (s.recovers used i.isLt j.isLt order).2.2.1 _ _ pos]
  have equal:(if rev then t.atDraw a true else t.atDraw a false)=t.atDraw a rev:=by cases rev <;> rfl
  rw [equal]
  have code:=oriented_slot s used i j order t _ _ (t.eligible a false) (t.eligible a true) rev
  simp only [Stage.atDraw,code]
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.oriented_count
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.Stage.eligible
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.stage_label
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.gram_labels
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.stage_count
