import ThirdVegaIndex
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Crown
open Vega Border Minimum PathStructure Regular DegreeReduction Cuts
noncomputable section
variable {n : ℕ}

namespace Small
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 850000
variable {w : V S}

theorem left_live (h : Weighted w) (rooted : 0<w r₀) (i) (off : i∉({y}:Finset S)) :
    0<w i := by
  by_cases eq : i=r₀
  · exact eq ▸ rooted
  exact h.active i eq (by simpa using off)
theorem right_live (h : Weighted w) (high : 0<w y) (i) (off : i∉({r₀}:Finset S)) :
    0<w i := by
  by_cases eq : i=y
  · exact eq ▸ high
  exact h.active i (by simpa using off) eq

theorem oriented13 (h : Weighted w) (bmrs : OrdinaryAndrasfai) (rooted : 0<w r₀)
    (high : 0<w y) (order : centre w≤ends w) : beta (graph 0) w<1/50 := by
  rcases lt_or_ge (centre w) (1/15) with low|big
  · exact short h rooted bmrs low
  have one : border w 2≤1/9:=by
    linarith only [h.both high,h.red_large rooted,h.blue_large,h.price_nonneg 0,h.price_nonneg 1]
  apply criterion h rooted
  · linarith only [big,order,ready h,h.price_nonneg 2]
  · linarith only [one,order]

theorem thirteen (h : Weighted w) (bmrs : OrdinaryAndrasfai) (rooted : 0<w r₀)
    (high : 0<w y) : beta (graph 0) w<1/50 := by
  rcases le_total (centre w) (ends w) with a|b
  · exact oriented13 h bmrs rooted high a
  obtain ⟨k,le⟩:=switch h turn turn_ok (by simp) (right_live h high)
  apply le.trans_lt (oriented13 k bmrs h.setup.first rooted _)
  change w b₁+w r₀≤w x+w y
  rwa [add_comm (w b₁)]

theorem oriented12 (h : Weighted w) (bmrs : OrdinaryAndrasfai) (rooted : 0<w r₀)
    (low : w y=0) (order : w x+w g≤w (q 2)+w (p 2)) : beta (graph 0) w<1/50 := by
  have first : centre w=w x:=add_eq_left.mpr low
  rcases lt_or_ge (w x) (1/15) with pre|high
  · exact short h rooted bmrs (first.trans_lt pre)
  obtain ⟨u,eu⟩:=switch h flip flip_ok (by simpa) (left_live h rooted)
  rcases lt_or_ge (w (q 2)) (1/15) with gap|heavy
  · apply eu.trans_lt (short u rooted bmrs _)
    change w (q 2)+w y<_
    rwa [low,add_zero]
  let v:=w ∘ back
  obtain ⟨k,le⟩:=switch h back back_ok (by simp) (left_live h rooted)
  have rv : border v 0=w (p 2):=by
    rw [redmass]
    change w y+w (p 2)=_
    rw [low,zero_add]
  have bv : border v 1=w (q 2)+w x:=bluemass v
  have gv : border v 2=w g:=greenmass v
  have cv : centre v=ends w:=rfl
  change Weighted v at k
  have half : w x+w g≤1/6 := by
    have d:=k.both (h.blue_pos 1)
    linarith only [d,rv,bv,gv,order]
  have blue : 5/48≤border v 1:=by linarith only [bv,high,heavy]
  rcases le_or_gt (price v 0+price v 2) (1/18) with slack|full
  · exact le.trans_lt (k.finish bluechoice (Or.inr ⟨blue,slack⟩))
  have ee : 1/18<ends w:=by linarith only [cv,k.price_total,k.price_nonneg 1,full]
  rcases le_or_gt (1/5) (centre w+border w 2+ends w) with test|fail
  · exact criterion h rooted test (by linarith only [first,greenmass w,half,ee])
  apply le.trans_lt (k.red_finish _ _)
  · linarith only [fail,high,heavy,first,greenmass w,ee,full,middlegap k,bv,gv]
  · linarith only [fail,first,high,h.price_nonneg 2,ready h,k.price_total,cv,k.price_nonneg 0]

theorem twelve (h : Weighted w) (bmrs : OrdinaryAndrasfai) (rooted : 0<w r₀)
    (low : w y=0) : beta (graph 0) w<1/50 := by
  rcases le_total (w x+w g) (w (q 2)+w (p 2)) with a|b
  · exact oriented12 h bmrs rooted low a
  obtain ⟨u,eu⟩:=switch h flip flip_ok (by simpa) (left_live h rooted)
  exact eu.trans_lt (oriented12 u bmrs rooted low b)

end Small
end
end SparseHalfSuite.Graphon.Third.Crown
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.oriented13
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.thirteen
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.oriented12
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.twelve
