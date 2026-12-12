import Rigidity_ModelRows
open Finset
namespace SparseHalfSuite.Deletion
noncomputable section

def occupation (r : Fin 5→ℝ) (i j : Fin 5) : ℝ :=
  if j=i ∨ j=i+3 then 1 else if j=i+1 then r i else 0

def relative (r : ℝ) (i j : Fin 5) : ℝ :=
  if j=i ∨ j=i+3 then 1 else if j=i+1 then r else 0

theorem translate_occupation (r : Fin 5→ℝ) (i j k : Fin 5) :
    occupation r (k+i) (k+j)=relative (r (k+i)) i j := by simp [occupation,relative,add_assoc]

theorem pair_occupations (r : Fin 5→ℝ) (lo : ∀ i,7/16≤r i) (hi : ∀ i,r i≤17/29) (k l : Fin 5) :
    let T := ∑ i,occupation r i k*occupation r i l
    (linked k l → 7/16≤T) ∧ (¬linked k l → T≤2+(17/29)^2) := by
  let d := l-k
  have rep : l=k+d := by dsimp [d];omega
  let f i := occupation r i k*occupation r i l
  have plus (j : Fin 5) : f (k+j)=relative (r (k+j)) j 0*relative (r (k+j)) j d := by
    have a := translate_occupation r j 0 k
    simp only [add_zero] at a
    change occupation r _ k*occupation r _ l=_
    rw [a,rep,translate_occupation]
  have add := five_cycle_mass f k
  have F0 : f k=f (k+0) := by rw [add_zero]
  conv_lhs at add => lhs;lhs;lhs;lhs;rw [F0]
  simp only [plus] at add
  change (linked k l → 7/16≤∑ i,f i) ∧ (¬linked k l → (∑ i,f i)≤_) 
  rw [←add]
  have link : linked k l ↔ d=1 ∨ d=4 := by unfold linked;dsimp [d];omega
  simp only [link]
  have sq i : (r i)^2≤(17/29)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hi i)) (show 0≤17/29+r i by linarith [lo i])]
  have cases : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
  rcases cases with h|h|h|h|h
  all_goals simp (config := {decide := true}) [h,relative];first | nlinarith only [sq (k+4)] |
    linarith only [lo k,lo (k+4),hi k,hi (k+1),hi (k+2),hi (k+3),hi (k+4)]

theorem model_rotation_mean (t : Fin 5→ℝ) (mass : ∑ i,t i=1) :
    (∑ i,forward t i)/5=1/50-(∑ i,(t i+t (i+3)-2/5)^2)/10 := by
  have m := rotation_mean t 1 mass
  have eq : (∑ i,forward t i)=∑ i,backward t i := by
    simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero,forward,backward]
    change t 0*(1/2-t 0-t 3)+(t 1*(1/2-t 1-t 4)+(t 2*(1/2-t 2-t 0)+(t 3*(1/2-t 3-t 1)+t 4*(1/2-t 4-t 2))))=
      t 1*(1/2-t 1-t 3)+(t 2*(1/2-t 2-t 4)+(t 3*(1/2-t 3-t 0)+(t 4*(1/2-t 4-t 1)+t 0*(1/2-t 0-t 2))))
    ring
  rw [sum_add_distrib,←eq] at m;linarith
end
end SparseHalfSuite.Deletion
#print axioms SparseHalfSuite.Deletion.translate_occupation
#print axioms SparseHalfSuite.Deletion.pair_occupations
#print axioms SparseHalfSuite.Deletion.model_rotation_mean
