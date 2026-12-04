import Inertia_Pentagon
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open Finset
namespace SparseHalfSuite.PentagonGluing
noncomputable section

theorem long_cycle_cut {I : Type} [Fintype I] (p : I→ℝ) (mass_one : ∑ i,p i=1)
    (next : Equiv.Perm I) (order : 6≤Fintype.card I) :
    ∃ i,p (next.symm i)+p (next i)≤(2/5)*(1-p i) := by
  have inhabited : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  letI : Nonempty I := inhabited
  by_contra! h
  have contradiction := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun i _=>h i)
  have cycle := Equiv.sum_comp next p
  have cycle' := Equiv.sum_comp next.symm p
  simp only [←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,
    card_univ,cycle,cycle',mass_one] at contradiction
  have bound : (6:ℝ)≤Fintype.card I := by exact_mod_cast order
  linarith

def side (p : Fin 5→ℝ) (i : Fin 5) := p i+p (i+1)
def cross (p : Fin 5→ℝ) (i : Fin 5) := p (i-1)*p i+p (i+1)*p (i+2)

theorem pentagon_cut {p : Fin 5→ℝ} (total : mass p=1) :
    (∃ i,p (i-1)+p (i+1)≤(2/5)*(1-p i)) ∨
    (∃ i,cross p i≤(2/5)*side p i*(1-side p i)) := by
  by_cases single : ∃ i,p (i-1)+p (i+1)≤(2/5)*(1-p i)
  · exact Or.inl single
  push_neg at single
  have positive : ∀ i,0≤coeff p i := by
    intro i
    have split : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases split with h|h|h|h|h <;> subst i
    all_goals
      first | change 0≤(5*(_+_)+2*_-2*mass p)/2
      rw [total]
    · have h := single 0;change (2/5)*(1-p 0)<p 4+p 1 at h;linarith
    · have h := single 1;change (2/5)*(1-p 1)<p 0+p 2 at h;linarith
    · have h := single 2;change (2/5)*(1-p 2)<p 1+p 3 at h;linarith
    · have h := single 3;change (2/5)*(1-p 3)<p 2+p 4 at h;linarith
    · have h := single 4;change (2/5)*(1-p 4)<p 3+p 0 at h;linarith
  right
  have paid := gluing_cut p total positive
  have gap : 0<4*diagonals p-3*edges p := paid.2.trans_le paid.1
  by_contra! h
  have neglected (i : Fin 5) : (2/5)*side p i*(mass p-side p i)<cross p i := by simpa [total] using h i
  have bill := add_lt_add (add_lt_add (add_lt_add (add_lt_add (neglected 0) (neglected 1))
    (neglected 2)) (neglected 3)) (neglected 4)
  change (2/5)*(p 0+p 1)*(mass p-(p 0+p 1))+(2/5)*(p 1+p 2)*(mass p-(p 1+p 2))+
    (2/5)*(p 2+p 3)*(mass p-(p 2+p 3))+(2/5)*(p 3+p 4)*(mass p-(p 3+p 4))+
    (2/5)*(p 4+p 0)*(mass p-(p 4+p 0))<
    p 4*p 0+p 1*p 2+(p 0*p 1+p 2*p 3)+(p 1*p 2+p 3*p 4)+
    (p 2*p 3+p 4*p 0)+(p 3*p 4+p 0*p 1) at bill
  unfold mass at bill
  unfold edges diagonals at gap
  linarith only [bill,gap]
end
end SparseHalfSuite.PentagonGluing
#print axioms SparseHalfSuite.PentagonGluing.long_cycle_cut
#print axioms SparseHalfSuite.PentagonGluing.pentagon_cut
