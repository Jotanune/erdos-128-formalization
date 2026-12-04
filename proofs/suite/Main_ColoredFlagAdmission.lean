import Main_ColoredGramLocations
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger

def ownerFits (shape:Shape):Option (Nat×Nat)→Prop
  | none=>True
  | some (t,i)=>∃ n,shape.widths[t]?=some n ∧ i<n

theorem flag_valid (s:Shape) (root color:Nat):ownerFits s (s.flagOf root color):=by
  cases h:key s.roots root with
  | none=>simp [Shape.flagOf,h,ownerFits]
  | some t=>
    cases f:key s.flags color with
    | none=>simp [Shape.flagOf,h,f,ownerFits]
    | some v=>
      cases nf:s.widths[t]? with
      | none=>simp [Shape.flagOf,h,f,nf,ownerFits]
      | some n=>
        by_cases hi:v<n <;> simp [Shape.flagOf,h,f,nf,hi,guard,Alternative.failure,ownerFits]

theorem draw_admitted (s:Shape) (k m:Nat) (u:ColourData (k+(m+m))) (right:Bool):
    ownerFits s (s.ownerOf k m (inducedColours u (leftRight k m right))):=by
  rw [owner_from_tail]
  exact flag_valid _ _ _

theorem own_slot (stage:Stage) (t n:Nat) (h:stage.shape.widths[t]?=some n):
    ∃ s∈rawSlots,s.stage=stage ∧ s.block=t ∧ s.width=n ∧ stage.shape.offsets[t]?=some s.offset:=by
  have bound:t<stage.shape.widths.size:=by
    by_contra hb
    rw [Array.getElem?_eq_none_iff.mpr (by omega)] at h
    contradiction
  let s:GramSlot:=⟨stage,t,n,stage.shape.offsets[t]?.getD gramAtlas.factors.size⟩
  have inLocal:s∈shapeSlots stage:=List.mem_map.mpr ⟨t,List.mem_range.mpr bound,by simp [s,h]⟩
  have all:s∈rawSlots:=by cases stage <;> simp [rawSlots,inLocal]
  have yes:=List.all_eq_true.mp gram_locations s all
  simp only [GramSlot.valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
  exact ⟨s,all,rfl,rfl,rfl,yes.1.2⟩

theorem ordered_location (stage:Stage) (t i j n:Nat) (size:stage.shape.widths[t]?=some n)
    (hi:i<n) (hj:j<n) (order:i≤j):
    ∃ off,stage.shape.offsets[t]?=some off ∧
       (decodedLocations[off+packed n i j]?.join)=some (stage,t,i,j) ∧ off+packed n i j<gramAtlas.factors.size:=by
  obtain ⟨s,hs,eq,own,width,offset⟩:=own_slot stage t n size
  have loc:=s.recovers hs (width.symm▸hi) (width.symm▸hj) order
  refine ⟨s.offset,offset,?_,?_⟩
  · simpa only [GramSlot.coord,GramSlot.code,eq,own,width] using loc.2.2.2.1
  · simpa only [GramSlot.coord,width] using loc.2.2.1

theorem forward_location (stage:Stage) (l r:Option (Nat×Nat)) (left:ownerFits stage.shape l) (right:ownerFits stage.shape r)
    {k:Nat} (position:stage.shape.positionOf l r false=some k):
    ∃ t i j,l=some (t,i) ∧ r=some (t,j) ∧ i≤j ∧
      (decodedLocations[k]?.join)=some (stage,t,i,j) ∧ k<gramAtlas.factors.size:=by
  cases l with
  | none=>simp [Shape.positionOf] at position
  | some a=>
    cases r with
    | none=>simp [Shape.positionOf] at position
    | some b=>
      obtain ⟨t,i⟩:=a;obtain ⟨q,j⟩:=b
      obtain ⟨n,hs,hi⟩:=left;obtain ⟨m,hh,hj⟩:=right
      by_cases qt:q=t
      · subst q
        have eq:n=m:=Option.some.inj (hs.symm.trans hh)
        subst m
        by_cases le:i≤j
        · obtain ⟨o,off,dec,small⟩:=ordered_location stage t i j n hs hi hj le
          have out:o+packed n i j=k:=by simpa [Shape.positionOf,hs,off,le,guard] using position
          exact ⟨t,i,j,rfl,rfl,le,out▸dec,out▸small⟩
        · simp [Shape.positionOf,hs,le,guard,Alternative.failure] at position
      · simp [Shape.positionOf,qt,guard,Alternative.failure] at position
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.flag_valid
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.draw_admitted
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.own_slot
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.ordered_location
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.forward_location
