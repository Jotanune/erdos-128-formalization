import ThirdVegaTwelve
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

def u : Fin 5→S := ![p 0,q 1,p 2,g,r₁]
def s : Fin 5→S := ![b₁,x,b₀,q 0,q 2]
abbrev apex := p 1
def rot (t : Fin 5) (i : S) : S :=
  if i=p 0 then u (t+3) else if i=q 1 then u (t+4) else if i=p 2 then u t else
  if i=g then u (t+1) else if i=r₁ then u (t+2) else
  if i=b₁ then s (t+3) else if i=x then s (t+4) else if i=b₀ then s t else
  if i=q 0 then s (t+1) else if i=q 2 then s (t+2) else i
theorem rot_ok (t : Fin 5) : Valid (rot t) {r₀,y} ∧ Shift (rot t) {r₀,y} := by
  fin_cases t <;> decide +kernel
theorem rot_x (t : Fin 5) : rot (t+1) x=s t:=by fin_cases t <;> decide +kernel

structure Blocked (w : V S) : Prop where
  wt : Weighted w
  gone : w r₀=0
  dead : w y=0
  bound : 1/50≤beta (graph 0) w

namespace Blocked
variable (h : Blocked w)
include h
theorem rotate (t : Fin 5) : Blocked (w ∘ rot t) := by
  obtain ⟨v,e⟩:=switch h.wt (rot t) (rot_ok t) (by
    simp only [mem_insert,mem_singleton]
    rintro i (rfl|rfl)
    · exact h.gone
    · exact h.dead) (by
    intro i hi
    simp only [mem_insert,mem_singleton,not_or] at hi
    exact h.wt.active i hi.1 hi.2)
  exact ⟨v,h.gone,h.dead,h.bound.trans e⟩

theorem shadows (bmrs : OrdinaryAndrasfai) (t : Fin 5) : 1/18<w (s t) := by
  have b:=h.rotate (t+1)
  by_contra! no
  apply b.bound.not_gt (b.wt.small bmrs _)
  change w (rot (t+1) x)+w y≤_
  rwa [rot_x,h.dead,add_zero]
end Blocked

end Small
end
end SparseHalfSuite.Graphon.Third.Crown
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.rot_ok
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.rot_x
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.Blocked.rotate
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.Blocked.shadows
