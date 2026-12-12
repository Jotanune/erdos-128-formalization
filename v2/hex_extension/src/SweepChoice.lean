import SweepPotential
open Finset
namespace SparseHalfSuite.Graphon.Third.Sweep
noncomputable section
set_option maxHeartbeats 1500000
variable {R : Type} [LinearOrder R] [Fintype R]

def first (A B:R→ℝ) (u v:R→ℝ) (e:ℝ) : Prop :=
  amount (tail A u)+amount (head B v)=1/2 ∧ tri (tail A u) (head B v)≤1/50+e

def second (A B C:R→ℝ) (u v:R→ℝ) (e:ℝ) : Prop :=
  amount (tail A u)+amount B+amount (head C v)=1/2 ∧
  tri (tail A u) B+tri B (head C v)+tri (head C v) (tail A u) ≤ 1/50+e

theorem consecutive {P : Chart R} (h : Admissible P) {e:ℝ} (pos : 0<e) :
    ∃ i u v, Prefix u ∧ Prefix v ∧
      (first (P i) (P (i+1)) u v e ∨ second (P i) (P (i+1)) (P (i+1+1)) u v e) :=by
  obtain ⟨i,u,p,best⟩:=h.near pos
  let s:=1/2-amount (tail (P i) u)
  have nn : 0≤s:=by
    unfold s
    linarith only [mass_tail (P i) u,h.small i,amount_pos (head_pos p (h.pos i))]
  rcases le_or_gt s (amount (P (i+1))) with lo|hi
  · obtain ⟨v,q,exact_mass⟩:=choose (h.pos _) nn lo
    have bill : amount (tail (P i) u)+amount (head (P (i+1)) v)=1/2:=by
      rw [exact_mass];unfold s;ring
    refine ⟨i,u,v,p,q,Or.inl ⟨bill,first_bill (h.pos _) (h.pos _) p q (h.thin _) bill ?_⟩⟩
    have z:=best i v q
    unfold margin at z
    linarith only [z]
  have bounded : s-amount (P (i+1)) ≤ amount (P (i+1+1)):=by
    unfold s
    linarith only [h.cycle i,h.small i,amount_pos (tail_pos p (h.pos i))]
  obtain ⟨v,q,exact_mass⟩:=choose (h.pos _) (sub_nonneg.mpr hi.le) bounded
  have bill : amount (tail (P i) u)+amount (P (i+1))+amount (head (P (i+1+1)) v)=1/2:=by
    rw [exact_mass];unfold s;ring
  refine ⟨i,u,v,p,q,Or.inr ⟨bill,second_bill (h.pos _) (h.pos _) (h.pos _) p q bill ?_⟩⟩
  have z:=best (i+1) v q
  have t:=h.move i
  unfold expenses at t
  unfold margin at z
  linarith only [t,z]

end
end SparseHalfSuite.Graphon.Third.Sweep
#print axioms SparseHalfSuite.Graphon.Third.Sweep.consecutive
