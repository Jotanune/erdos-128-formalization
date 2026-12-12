import ThirdVegaPerm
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

def ends (w : V S) := w r₀+w b₁
theorem redmass (w : V S) : border w 0=w r₀+w r₁ := by
  simp [border,zonal,Fintype.sum_sum_type,Fin.sum_univ_two,zone,core,r₀,r₁,red,root]
theorem bluemass (w : V S) : border w 1=w b₀+w b₁ := by
  simp [border,zonal,Fintype.sum_sum_type,Fin.sum_univ_two,zone,core,b₀,b₁,blue]
theorem greenmass (w : V S) : border w 2=w g := by
  simp [border,zonal,Fintype.sum_sum_type,Fin.sum_univ_two,zone,core,g,green]

theorem bluechoice : Choice 1 0 2:=⟨by decide,by decide,by decide⟩
theorem redchoice : Choice 0 1 2:=⟨by decide,by decide,by decide⟩
theorem middlegap (h : Weighted w) :
    border w 1+price w 0+price w 2≤border w 0+border w 2 := by
  have a:=h.setup.crossing bluechoice.jk
  have b:=h.setup.sum_poles bluechoice
  have m:=zone_mass zone (core w)
  rw [Fin.sum_univ_three] at m
  unfold border price
  linarith only [a,b,m]

theorem ready (h : Weighted w) :
    ends w+price w 2≤border w 2 := by
  exact h.miss_pair (green 0) (red 0) (blue 1) (h.green_pos 0)
    (by simp [red,blue]) (by simp [zone,red,green]) (by simp [zone,blue,green])
    (by rw [gr,if_neg];exact Nat.lt_irrefl 0)
    (by rw [symmetry 0,bg,if_neg];exact (by decide : ¬1≤(0:ℕ)))

theorem bluefinish (h : Weighted w) (rooted : 0<w r₀) (mass : 1/10≤border w 1)
    (cheap : price w 0+price w 2<1/15) : beta (graph 0) w<1/50 :=
  h.finish bluechoice (Or.inl ⟨mass,cheap,h.ordered 0 2 (h.red_large rooted)⟩)

theorem short (h : Weighted w) (rooted : 0<w r₀) (bmrs : OrdinaryAndrasfai)
    (cheap : centre w<1/15) : beta (graph 0) w<1/50 := by
  by_cases r : 1/10≤border w 0
  · exact h.red_finish r (by linarith only [h.price_total,h.price_nonneg 0,cheap])
  by_cases b : 1/10≤border w 1
  · exact bluefinish h rooted b (by linarith only [h.price_total,h.price_nonneg 1,cheap])
  apply h.tiny bmrs
  intro i
  fin_cases i
  · change border w 0≤_
    linarith only [r]
  · change border w 1≤_
    linarith only [b]
  · change border w 2≤_
    linarith only [b,h.blue_large,h.price_nonneg 1]

theorem criterion (h : Weighted w) (rooted : 0<w r₀)
    (large : 1/5≤centre w+border w 2+ends w)
    (little : centre w+border w 2-ends w<2/15) :
    beta (graph 0) w<1/50 := by
  rcases le_total (price w 1) (price w 0) with a|b
  · apply h.red_finish
    · linarith only [a,h.price_total,ready h,large,h.red_large rooted]
    · linarith only [a,h.price_total,ready h,little]
  · apply bluefinish h rooted
    · linarith only [b,h.price_total,ready h,large,h.blue_large]
    · linarith only [b,h.price_total,ready h,little]

end Small
end
end SparseHalfSuite.Graphon.Third.Crown
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.redmass
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.bluemass
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.greenmass
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.middlegap
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.ready
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.bluefinish
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.short
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.criterion
