import ThirdVegaPentagon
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

theorem sum_sites (f : V S) :
    (∑ i,f i)=f r₀+f r₁+(f b₀+f b₁+f g)+(f (p 0)+f (p 1)+f (p 2)+
    (f (q 0)+f (q 1)+f (q 2)+(f x+f y))) := by
  simp [Fintype.sum_sum_type,Fin.sum_univ_two,Fin.sum_univ_three,Fin.sum_univ_one]
  rfl

def initial (w : V S) := w apex+w (u 2)+w (u 0)+w (u 4)
namespace Blocked
variable (h : Blocked w)
include h

theorem total : w (u 0)+w (u 1)+w (u 2)+w (u 3)+w (u 4)+
    w (s 0)+w (s 1)+w (s 2)+w (s 3)+w (s 4)+w apex=1 := by
  have b:=h.wt.law.2
  rw [sum_sites] at b
  change w r₀+w r₁+(w b₀+w b₁+w g)+(w (p 0)+w (p 1)+w (p 2)+
    (w (q 0)+w (q 1)+w (q 2)+(w x+w y)))=1 at b
  change w (p 0)+w (q 1)+w (p 2)+w g+w r₁+
    w b₁+w x+w b₀+w (q 0)+w (q 2)+w (p 1)=1
  linarith only [b,h.gone,h.dead]

theorem selected : price (w ∘ rot 3) 1=1/3+w (s 1)+w (s 3)-initial w := by
  let v:=w ∘ rot 3
  have l:=bluemass v
  change border v 1=w (s 3)+w (s 1) at l
  have d : price v 1=2*border v 1+w (s 4)+w (s 0)+w (s 2)+w (u 1)+w (u 3)+w y-2/3 := by
    unfold price Border.slack excess side
    simp only [Fin.sum_univ_three]
    change (border v 1+(w (s 4)+w (u 2)+w (s 0)+w (s 2))-w (u 2)-1/3)+
      (border v 1+(w (u 1)+w apex+w (u 3)+w y)-w apex-1/3)=_
    ring
  change price v 1=_
  unfold initial
  linarith only [h.total,l,d,h.dead]

theorem missing (bmrs : OrdinaryAndrasfai) :
    1/2-initial w<w (s 2)+1/9-w (s 1)-w (s 3) := by
  let v:=w ∘ rot 3
  have t : Blocked v:=h.rotate 3
  have b : border v 1=w (s 3)+w (s 1):=bluemass v
  have large : 5/48≤border v 1:=by linarith only [b,h.shadows bmrs 3,h.shadows bmrs 1]
  have pay : 1/18<price v 0+price v 2:=by
    by_contra! no
    exact t.bound.not_gt (t.wt.finish bluechoice (Or.inr ⟨large,no⟩))
  have a : centre v=w (s 2):=add_eq_left.mpr h.dead
  have c:=h.selected
  change price v 1=_ at c
  linarith only [c,pay,t.wt.price_total,a]

theorem short_u (bmrs : OrdinaryAndrasfai) : w (u 2)<1/10 := by
  let v:=w ∘ rot 0
  have t : Blocked v:=h.rotate 0
  have m : border v 0=w (u 2):=by
    rw [redmass,t.gone,zero_add]
    rfl
  by_contra! bad
  have a:=t.wt.setup.sum_poles redchoice
  change w apex+w (u 0)+w (u 4)+w (s 2)=2/3-2*border v 0-
    (price v 1+price v 2) at a
  have b:=h.missing bmrs
  unfold initial at b
  apply t.bound.not_gt (t.wt.red_finish (bad.trans_eq m.symm) _)
  linarith only [m,bad,a,b,h.shadows bmrs 1,h.shadows bmrs 3]

theorem pentagon (bmrs : OrdinaryAndrasfai) (t : Fin 5) : w (u t)<1/10 :=
  (h.rotate t).short_u bmrs
end Blocked

end Small
end
end SparseHalfSuite.Graphon.Third.Crown
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.Blocked.total
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.Blocked.selected
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.Blocked.missing
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.Blocked.short_u
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.Blocked.pentagon
