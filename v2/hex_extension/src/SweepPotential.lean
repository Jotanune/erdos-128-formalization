import SweepPayment
open Finset
namespace SparseHalfSuite.Graphon.Third.Sweep
noncomputable section
set_option maxHeartbeats 1500000
variable {R : Type} [LinearOrder R] [Fintype R]

abbrev Chart (R : Type):=Fin 3→R→ℝ
def expenses (P : Chart R) (i : Fin 3) :=score (P i) (P (i+1)) 1
def offset (P : Chart R) : Fin 3→ℝ:=![0,expenses P 0,expenses P 0+expenses P 1]
def margin (P : Chart R) (i : Fin 3) (u : R→ℝ):=
  offset P i+score (P i) (P (i+1)) u+loss (P i) (P (i+1)) u

structure Admissible (P : Chart R) : Prop where
  pos : ∀ i r,0≤P i r
  mass : amount (P 0)+amount (P 1)+amount (P 2)=1
  small : ∀ i,amount (P i)≤2/5
  thin : ∀ i,Narrow (P i) (P (i+1))
  paid : 0≤expenses P 0+expenses P 1+expenses P 2

namespace Admissible
variable {P : Chart R} (h : Admissible P)
include h
theorem move (i : Fin 3) : offset P (i+1) ≤ offset P i+expenses P i:=by
  fin_cases i
  · change expenses P 0≤0+expenses P 0
    simp
  · exact le_rfl
  · exact h.paid

theorem cycle (i : Fin 3) : amount (P i)+amount (P (i+1))+amount (P (i+1+1))=1:=by
  fin_cases i
  · exact h.mass
  · change amount (P 1)+amount (P 2)+amount (P 0)=1
    linarith only [h.mass]
  · change amount (P 2)+amount (P 0)+amount (P 1)=1
    linarith only [h.mass]

theorem near {e:ℝ} (pos : 0<e) :
    ∃ i u,Prefix u ∧ ∀ j v,Prefix v → margin P i u≤margin P j v+e:=by
  let S:= {x:ℝ | ∃ i u,Prefix u ∧ x=margin P i u}
  have nonempty : S.Nonempty:=⟨_,0,0,prefix_zero,rfl⟩
  let L (i):=offset P i + (-3/10*amount (P i)-fee (P i) (P (i+1)) 1)
  obtain ⟨i,_,best⟩:=exists_min_image univ L univ_nonempty
  have bounded : BddBelow S:=by
    refine ⟨L i,?_⟩
    rintro x ⟨j,v,p,rfl⟩
    apply (best j (mem_univ _)).trans
    unfold L margin
    rw [add_assoc]
    exact add_le_add_left (score_lower (h.pos _) (h.pos _) p) _
  obtain ⟨x,⟨j,u,p,rfl⟩,near⟩:=exists_lt_of_csInf_lt nonempty (lt_add_of_pos_right (sInf S) pos)
  refine ⟨j,u,p,?_⟩
  intro r v q
  exact near.le.trans (add_le_add_right (csInf_le bounded ⟨r,v,q,rfl⟩) _)

end Admissible

end
end SparseHalfSuite.Graphon.Third.Sweep
#print axioms SparseHalfSuite.Graphon.Third.Sweep.Admissible.move
#print axioms SparseHalfSuite.Graphon.Third.Sweep.Admissible.cycle
#print axioms SparseHalfSuite.Graphon.Third.Sweep.Admissible.near
