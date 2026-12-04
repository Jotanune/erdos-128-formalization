import Main_ColoredFlagAdmission
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger

theorem reverse_flags (s:Shape) (u v:Option (Nat×Nat)):
    s.positionOf u v true=s.positionOf v u false:=by
  cases u with
  | none=>cases v with
    | none=>rfl
    | some p=>rcases p with ⟨t,j⟩;rfl
  | some a=>
    rcases a with ⟨t,i⟩
    cases v with
    | none=>rfl
    | some b=>
      rcases b with ⟨q,j⟩
      by_cases qt:q=t
      · subst q;rfl
      · simp [Shape.positionOf,qt,Ne.symm qt,guard,Alternative.failure]

theorem slot_points (s:GramSlot) (used:s∈rawSlots) (i j:Fin s.width) (order:i≤j)
    (stage:Stage) (u v:Option (Nat×Nat)) (left:ownerFits stage.shape u) (right:ownerFits stage.shape v):
    stage.shape.positionOf u v false=some (s.coord i j) ↔
      stage=s.stage ∧ u=some (s.block,i.val) ∧ v=some (s.block,j.val):=by
  obtain ⟨size,start,_,own,_⟩:=s.recovers used i.isLt j.isLt order
  constructor
  · intro pay
    obtain ⟨t,a,b,l,r,_,code,_⟩:=forward_location stage u v left right pay
    have same:(stage,t,a,b)=s.code i j:=Option.some.inj (code.symm.trans own)
    change (stage,t,a,b)=(s.stage,s.block,i.val,j.val) at same
    simp only [Prod.mk.injEq] at same
    exact ⟨same.1,by simpa only [same.2.1,same.2.2.1] using l,by simpa only [same.2.1,same.2.2.2] using r⟩
  · rintro ⟨rfl,rfl,rfl⟩
    simp [Shape.positionOf,size,start,guard,GramSlot.coord,order,show i.val≤j.val from order]

theorem oriented_slot (s:GramSlot) (used:s∈rawSlots) (i j:Fin s.width) (order:i≤j)
    (stage:Stage) (u v:Option (Nat×Nat)) (left:ownerFits stage.shape u) (right:ownerFits stage.shape v) (rev:Bool):
    stage.shape.positionOf u v rev=some (s.coord i j) ↔
      stage=s.stage ∧ (if rev then v else u)=some (s.block,i.val) ∧ (if rev then u else v)=some (s.block,j.val):=by
  cases rev with
  | false=>exact slot_points s used i j order stage u v left right
  | true=>rw [reverse_flags];exact slot_points s used i j order stage v u right left

theorem position_range (stage:Stage) (u v:Option (Nat×Nat)) (l:ownerFits stage.shape u) (r:ownerFits stage.shape v)
    (rev:Bool) (j:Nat) (eq:stage.shape.positionOf u v rev=some j):j<gramAtlas.factors.size:=by
  cases rev with
  | false=>obtain ⟨_,_,_,_,_,_,_,small⟩:=forward_location stage u v l r eq;exact small
  | true=>rw [reverse_flags] at eq;obtain ⟨_,_,_,_,_,_,_,small⟩:=forward_location stage v u r l eq;exact small
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.reverse_flags
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.slot_points
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.oriented_slot
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.position_range
