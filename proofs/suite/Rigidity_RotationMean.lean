import Rigidity_DeletionBudget
open Finset
namespace SparseHalfSuite.Deletion
noncomputable section

def forward (s : Fin 5→ℝ) (i : Fin 5) := s i*(1/2-s i-s (i+3))
def backward (s : Fin 5→ℝ) (i : Fin 5) := s (i+1)*(1/2-s (i+1)-s (i+3))
def variation (s : Fin 5→ℝ) := ∑ i,|s i-s (i+1)|

theorem rotation_mean (s : Fin 5→ℝ) (g : ℝ) (mass : ∑ i,s i=g) :
    (∑ i,(forward s i+backward s i))/10=
      g/10-2*g^2/25-(∑ i,(s i+s (i+3)-2*g/5)^2)/10 := by
  subst g
  simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
  change (((s 0*(1/2-s 0-s 3))+(s 1*(1/2-s 1-s 3)))+(((s 1*(1/2-s 1-s 4))+(s 2*(1/2-s 2-s 4)))+(((s 2*(1/2-s 2-s 0))+(s 3*(1/2-s 3-s 0)))+(((s 3*(1/2-s 3-s 1))+(s 4*(1/2-s 4-s 1)))+((s 4*(1/2-s 4-s 2))+(s 0*(1/2-s 0-s 2)))))))/10=(s 0+(s 1+(s 2+(s 3+s 4))))/10-2*(s 0+(s 1+(s 2+(s 3+s 4))))^2/25-((s 0+s 3-2*(s 0+(s 1+(s 2+(s 3+s 4))))/5)^2+((s 1+s 4-2*(s 0+(s 1+(s 2+(s 3+s 4))))/5)^2+((s 2+s 0-2*(s 0+(s 1+(s 2+(s 3+s 4))))/5)^2+((s 3+s 1-2*(s 0+(s 1+(s 2+(s 3+s 4))))/5)^2+(s 4+s 2-2*(s 0+(s 1+(s 2+(s 3+s 4))))/5)^2))))/10
  ring

theorem mass_variation (s : Fin 5→ℝ) (k : Fin 5) :
    5*s k-(∑ i,s i)≤2*variation s := by
  have up i := le_abs_self (s i-s (i+1))
  have dn i := neg_abs_le (s i-s (i+1))
  have hh (i : Fin 5) : -(s i-s (i+1))≤|s i-s (i+1)| := by linarith only [dn i]
  have z : 5*s k-(s 0+(s 1+(s 2+(s 3+s 4))))≤2*(|s 0-s 1|+(|s 1-s 2|+(|s 2-s 3|+(|s 3-s 4|+|s 4-s 0|)))) := by
    have H := fun i=>And.intro (up i) (hh i)
    have h0 : s 0-s 1≤|s 0-s 1| ∧ -(s 0-s 1)≤|s 0-s 1| := H 0
    have h1 : s 1-s 2≤|s 1-s 2| ∧ -(s 1-s 2)≤|s 1-s 2| := H 1
    have h2 : s 2-s 3≤|s 2-s 3| ∧ -(s 2-s 3)≤|s 2-s 3| := H 2
    have h3 : s 3-s 4≤|s 3-s 4| ∧ -(s 3-s 4)≤|s 3-s 4| := H 3
    have h4 : s 4-s 0≤|s 4-s 0| ∧ -(s 4-s 0)≤|s 4-s 0| := H 4
    have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
    rcases cases with h|h|h|h|h <;> subst k <;> linarith only [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]
  simp only [variation,Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
  exact z

theorem oriented_bill {a b c B z : ℝ} (front : B≤a*(1/2-a-b)-z)
    (back : B≤c*(1/2-c-b)-z) :
    2*B≤a*(1/2-a-b)+c*(1/2-c-b)-|a-c| *(a+b+c-1/2)-2*z := by
  by_cases le : a≤c
  · rw [abs_of_nonpos (sub_nonpos.mpr le)];nlinarith only [back]
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge le))];nlinarith only [front]

theorem rotations_charge (s holes : Fin 5→ℝ) (k : Fin 5) {g a B : ℝ}
    (mass : ∑ i,s i=g) (g0 : 23/25≤g) (a1 : a≤379/1000) (maximal : ∀ i,s i≤s k)
    (triple : ∀ i,g-a≤s i+s (i+3)+s (i+1)) (bad : 23/1000≤B)
    (pay : ∀ i,B≤forward s i-((1/2-a)/s k)*holes i ∧ B≤backward s i-((1/2-a)/s k)*holes i) :
    (∑ i,holes i)<49/5000 := by
  let z := s k-g/5
  have sumMax := sum_le_sum (s:=univ) (fun i _=>maximal i)
  simp only [mass,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sumMax
  norm_num at sumMax
  have z0 : 0≤z := by dsimp [z];linarith
  have sk : 0<s k := by linarith
  have tax i := oriented_bill (a:=s i) (b:=s (i+3)) (c:=s (i+1)) (pay i).1 (pay i).2
  let D := (1/2-a)/s k
  have one i : 2*B≤(forward s i+backward s i)-(g-a-1/2)*|s i-s (i+1)|-(2*D)*holes i := by
    have price := mul_le_mul_of_nonneg_right (triple i) (abs_nonneg (s i-s (i+1)))
    dsimp [forward,backward,D]
    nlinarith only [tax i,price]
  have tot := sum_le_sum (s:=univ) (fun i _=>one i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_sub_distrib,←mul_sum] at tot
  norm_num at tot
  have avg := rotation_mean s g mass
  have loss := sum_nonneg (s:=univ) (fun i _=>sq_nonneg (s i+s (i+3)-2*g/5))
  have var := mass_variation s k
  rw [mass] at var
  have floor := mul_le_mul_of_nonneg_left var (show 0≤g-a-1/2 by linarith)
  change 5*(2*B)≤(∑ i,(forward s i+backward s i))-(g-a-1/2)*variation s-2*D*(∑ i,holes i) at tot
  apply missing_edges (g:=g) (a:=a) (z:=z) g0 a1 z0
  have denom : g+5*z=5*s k := by dsimp [z];ring
  have clear : (1/2-a)*(∑ i,holes i)/(g+5*z)=D*(∑ i,holes i)/5 := by
    rw [denom];dsimp [D];field_simp [sk.ne'];ring_nf;simp
  rw [clear];dsimp [z]
  nlinarith only [tot,avg,loss,floor,bad]
end
end SparseHalfSuite.Deletion
#print axioms SparseHalfSuite.Deletion.rotation_mean
#print axioms SparseHalfSuite.Deletion.mass_variation
#print axioms SparseHalfSuite.Deletion.oriented_bill
#print axioms SparseHalfSuite.Deletion.rotations_charge
