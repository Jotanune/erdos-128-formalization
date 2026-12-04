import Main_ColoredOrientedBuckets
import Main_ColoredSparseOrbit
open Finset
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger

def GramSlot.indicator (s:GramSlot) (i j:Fin s.width) (a:ColourSix) (rev:Bool):Int:=
  if s.stage.draw a rev=some (s.block,i.val) ∧ s.stage.draw a (!rev)=some (s.block,j.val) then 1 else 0

theorem GramSlot.label_port (s:GramSlot) (used:s∈rawSlots) (i j:Fin s.width) (order:i≤j) (a:ColourSix) (rev:Bool):
    incidence (if rev then gramAtlas.factors.size+s.coord i j else s.coord i j) (gramAtlas.labelled a)=
      s.indicator i j a rev:=by
  simp only [gram_labels,incidence_append,stage_count s used i j order,GramSlot.indicator]
  cases h:s.stage <;> cases rev <;> simp [h]

theorem outside_weight (v:Weights) (j:Nat) (missing:¬j<v.size):atW v j=0:=by
  simp [atW,Array.getElem?_eq_none (by omega: v.size≤j)]

theorem gram_raw_port (v:GramAtlas) (c:Column) (j:Nat) (small:j<v.factors.size) (rev:Bool):
    incidence (if rev then v.factors.size+j else j) (v.raw c)=atW v.factors j*incidence j c:=by
  induction c with
  | nil=>simp [GramAtlas.raw,incidence]
  | cons p t ih=>
    rcases p with ⟨k,b⟩
    let s:=v.factors.size
    have low:∀ m,m<s→m≠s+j:=by omega
    have high:s+k≠j:=by omega
    by_cases zero:atW v.factors k=0
    · by_cases eq:k=j
      · subst k;simp [GramAtlas.raw,zero] at ih ⊢;exact ih
      · simp only [GramAtlas.raw,List.flatMap_cons,zero,if_pos,List.nil_append] at ih ⊢
        simpa [incidence,eq] using ih
    · have hsmall:k<s:=by by_contra fail;exact zero (outside_weight _ _ fail)
      have ld:k≠s+j:=low _ hsmall
      by_cases eq:k=j
      · subst k
        have n1:v.factors.size+j≠j:=high
        have n2:j≠v.factors.size+j:=ld
        have exists_:v.factors≠#[]:=fun eq=>by simp [eq] at small
        cases rev <;> simp [GramAtlas.raw,zero,incidence_append,incidence,n1,n2,exists_,mul_add] at ih ⊢ <;> omega
      · cases rev <;> simp [GramAtlas.raw,List.flatMap_cons,zero,incidence_append,incidence,eq,ld,high,s,add_mul,mul_add] at ih ⊢ <;> omega

theorem GramSlot.port_price (s:GramSlot) (used:s∈rawSlots) (i j:Fin s.width) (order:i≤j) (rev:Bool)
    (a:ColourSix) (c:Column) (match_:gramAtlas.matches a c=true):
    (incidence (s.coord i j) c:ℝ)/(s.stage.divisor:ℝ)=
      featureMean (fun z=>(s.indicator i j z rev:ℝ)) a:=by
  obtain ⟨_,_,cap,_,factor⟩:=s.recovers used i.isLt j.isLt order
  have two:(if rev then gramAtlas.factors.size+s.coord i j else s.coord i j)<2*gramAtlas.factors.size:=by cases rev <;> dsimp <;> omega
  have part:=normalized_orbit gramAtlas a c match_ two
  simp only [gram_raw_port _ _ _ cap,s.label_port used i j order,Int.cast_mul] at part
  rw [←part]
  have prod:(atW gramAtlas.factors (s.coord i j):ℝ)*(s.stage.divisor:ℝ)=720:=by exact_mod_cast factor
  have dn:(s.stage.divisor:ℝ)≠0:=by intro z;rw [z,mul_zero] at prod;norm_num at prod
  apply (div_eq_iff dn).mpr
  linear_combination (norm := ring_nf) -(incidence (s.coord i j) c:ℝ)/720*prod

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.GramSlot.label_port
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.outside_weight
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.gram_raw_port
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.GramSlot.port_price
