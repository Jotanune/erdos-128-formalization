import Main_ColoredOriginalRegions
import Main_ColoredMarkedOrbitData
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger

def markPhysical (k:MarkPrice):MarkPrice:=match k with
  | .regime _=>.regime true
  | u=>u

def markSign (k:MarkPrice):ℚ:=match k with
  | .regime false=> -1
  | _=>1

theorem mark_sign (k:MarkPrice):(markSign k:ℝ)=k.sign ∧
    markPrimitiveField (some (markPhysical k))=k.field (489/20000):=by
  cases k with
  | regime b=>cases b <;> exact ⟨by norm_num [markSign,MarkPrice.sign],rfl⟩
  | _=>exact ⟨by norm_num [markSign,MarkPrice.sign],rfl⟩

def markDescriptor (i:Fin 17) (f:Formula):Bool:=match f with
  | .marked k=>match nonzeroAxes axes1 i f with
    | [a]=>decide (f.coeff i a.primitive=markSign k ∧ a.width=1 ∧ a.offset≠0 ∧ a.offset<25 ∧
       a.offset<markedAtlas.factors.size ∧ (a.offset,some (markPhysical k))∈markedAtlas.rows ∧
       atW markedAtlas.factors a.offset*a.divisor=14400000)
    | _=>false
  | _=>false

theorem mark_descriptors : (markedAtlas.rows.map Prod.fst).Nodup ∧ ∀ i:Fin 17,(assignedMarks i).all (markDescriptor i)=true := by native_decide

theorem mark_description (i:Fin 17) (f:Formula) (used:f∈assignedMarks i):
    ∃ (k:MarkPrice) (a:Axis),f=.marked k ∧ nonzeroAxes axes1 i f=[a] ∧ f.coeff i a.primitive=markSign k ∧
      a.width=1 ∧ a.offset≠0 ∧ a.offset<25 ∧ a.offset<markedAtlas.factors.size ∧
      (a.offset,some (markPhysical k))∈markedAtlas.rows ∧ atW markedAtlas.factors a.offset*a.divisor=14400000:=by
  have yes:=List.all_eq_true.mp (mark_descriptors.2 i) f used
  cases f <;> try contradiction
  case marked k=>
    cases sel:nonzeroAxes axes1 i (.marked k) with
    | nil=>simp [markDescriptor,sel] at yes
    | cons a t=>
      cases t with
      | nil=>exact ⟨k,a,rfl,rfl,by simpa only [markDescriptor,sel,decide_eq_true_eq] using yes⟩
      | cons b t=>simp [markDescriptor,sel] at yes
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.mark_sign
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.mark_descriptors
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.mark_description
