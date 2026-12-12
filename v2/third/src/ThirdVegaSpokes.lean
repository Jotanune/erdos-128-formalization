import ThirdVegaPivot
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

namespace Blocked
variable (h : Blocked w)
include h
theorem rim (t : Fin 5) : 1/3≤w (u (t+1))+w (u (t+4))+w (s (t+1))+w (s (t+4)) := by
  let v:=w ∘ rot t
  have b : 0≤border v 2+side (right v) (v x)-right v 2-1/3:=
    ((h.rotate t).wt.setup.nonneg 2).1
  unfold side at b
  rw [greenmass,Fin.sum_univ_three] at b
  change 0≤w (u (t+1))+(w (s (t+1))+w (u (t+4))+w (s (t+2))+w (s (t+4)))-
    w (s (t+2))-1/3 at b
  linarith only [b]

theorem apex_small : w apex≤1/6 := by
  have d0 : 1/3≤w (u 1)+w (u 4)+w (s 1)+w (s 4):=h.rim 0
  have d1 : 1/3≤w (u 2)+w (u 0)+w (s 2)+w (s 0):=h.rim 1
  have d2 : 1/3≤w (u 3)+w (u 1)+w (s 3)+w (s 1):=h.rim 2
  have d3 : 1/3≤w (u 4)+w (u 2)+w (s 4)+w (s 2):=h.rim 3
  have d4 : 1/3≤w (u 0)+w (u 3)+w (s 0)+w (s 3):=h.rim 4
  linarith only [h.total,d0,d1,d2,d3,d4]
end Blocked

def purchase (w : V S) (t : ℝ) (i : S) :=
  if i=apex ∨ i=u 2 ∨ i=u 0 ∨ i=u 4 then w i else if i=s 2 then t else 0
theorem charge (w : V S) (t : ℝ) (f : V S) :
    (∑ i,purchase w t i*f i) =
    w apex*f apex+w (u 2)*f (u 2)+w (u 0)*f (u 0)+w (u 4)*f (u 4)+t*f (s 2) := by
  rw [sum_sites]
  change 0*f r₀+w r₁*f r₁+(t*f b₀+0*f b₁+0*f g)+
    (w (p 0)*f (p 0)+w (p 1)*f (p 1)+w (p 2)*f (p 2)+
      (0*f (q 0)+0*f (q 1)+0*f (q 2)+(0*f x+0*f y)))=
    w (p 1)*f (p 1)+w (p 2)*f (p 2)+w (p 0)*f (p 0)+w r₁*f r₁+t*f b₀
  ring

theorem purchasable (law : capacities w) {t : ℝ} (pos : 0≤t) (bound : t≤w (s 2))
    (mass : t+initial w=1/2) : purchase w t∈halves w := by
  constructor
  · intro i
    unfold purchase
    split
    · exact ⟨law.1 _,le_rfl⟩
    split
    · rename_i eq
      exact ⟨pos,eq ▸ bound⟩
    · exact ⟨le_rfl,law.1 _⟩
  · have c:=charge w t (fun _=>1)
    simp only [mul_one] at c
    unfold initial at mass
    linarith only [mass,c]

theorem purchase_cost (w : V S) (t : ℝ) :
    energy (graph 0) (purchase w t)=w (u 0)*w (u 4)+w apex*t := by
  have r (i : S) : row (graph 0) (purchase w t) i=
      w apex*graph 0 i apex+w (u 2)*graph 0 i (u 2)+w (u 0)*graph 0 i (u 0)+
      w (u 4)*graph 0 i (u 4)+t*graph 0 i (s 2) := by
    unfold row
    simp_rw [mul_comm (graph 0 i _)]
    exact charge w t (graph 0 i)
  unfold energy R4Rounding.cost form
  rw [charge]
  simp only [r,adjacency]
  change (w apex*(w apex*0+w (u 2)*0+w (u 0)*0+w (u 4)*0+t*1)+
    w (u 2)*(w apex*0+w (u 2)*0+w (u 0)*0+w (u 4)*0+t*0)+
    w (u 0)*(w apex*0+w (u 2)*0+w (u 0)*0+w (u 4)*1+t*0)+
    w (u 4)*(w apex*0+w (u 2)*0+w (u 0)*1+w (u 4)*0+t*0)+
    t*(w apex*1+w (u 2)*0+w (u 0)*0+w (u 4)*0+t*0))/2=_
  ring

end Small
end
end SparseHalfSuite.Graphon.Third.Crown
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.Blocked.rim
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.Blocked.apex_small
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.charge
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.purchasable
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.purchase_cost
