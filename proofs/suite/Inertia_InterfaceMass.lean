import Inertia_PhysicalForest
import Main_MarkedCost
open Finset R3Spectral
namespace SparseHalfSuite.PentagonGluing
open Cuts
noncomputable section

theorem independent_row_count : ∀ f : Fin 5→Bool, (∀ j : Fin 5,¬(f j=true ∧ f (j+1)=true)) →
    (∑ j,(f j).toNat)≤2 := by decide

theorem interface_size (E : Fin 5→Fin 5→Bool)
    (ind : ∀ i j : Fin 5,¬(E i j=true ∧ E i (j+1)=true)) :
    (∑ i,∑ j,bit (E i j))≤10 := by
  have cast (b : Bool) : (b.toNat:ℝ)=bit b := by cases b <;> norm_num [bit]
  have row i : (∑ j,bit (E i j))≤2 := by
    have count := independent_row_count (E i) (ind i)
    simp_rw [←cast];exact_mod_cast count
  have total := sum_le_sum (s:=univ) (fun i _=>row i)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using total.trans_eq (by norm_num)

variable {I J : Type} [Fintype I] [Fintype J]

/-- Crossing form between two normalized collections of uniform pentagons.
A row can meet at most two vertices of the opposite pentagon. -/
theorem crossing_mass (p : V I) (q : V J) (p0 : ∀ i,0≤p i) (q0 : ∀ j,0≤q j)
    (B : I→J→Bool) (E : (I×Fin 5)→(J×Fin 5)→Bool)
    (ind : ∀ i j s t,¬(E (i,s) (j,t)=true ∧ E (i,s) (j,t+1)=true))
    (near : ∀ i j s t,E (i,s) (j,t)=true → B i j=true)
    (budget : (∑ i,∑ j,p i*q j*bit (B i j))≤2/5) :
    (∑ a : I×Fin 5,∑ b : J×Fin 5,(p a.1/5)*bit (E a b)*(q b.1/5))≤4/25 := by
  have bound i j : (∑ s,∑ t,bit (E (i,s) (j,t)))≤10*bit (B i j) := by
    cases b : B i j with
    | true => simpa [bit] using interface_size (fun s t=>E (i,s) (j,t)) (ind i j)
    | false =>
      have empty (s t : Fin 5) : E (i,s) (j,t)=false := by cases a : E (i,s) (j,t) with
        | false=>rfl
        | true=>have := near i j s t a;simp [b] at this
      simp [empty,bit]
  have block i j : (∑ s,∑ t,p i/5*bit (E (i,s) (j,t))*(q j/5))≤
      (2/5)*(p i*q j*bit (B i j)) := by
    have move s t : p i/5*bit (E (i,s) (j,t))*(q j/5)=(p i*q j/25)*bit (E (i,s) (j,t)) := by ring
    simp_rw [move,←mul_sum]
    have non := div_nonneg (mul_nonneg (p0 i) (q0 j)) (by norm_num : (0:ℝ)≤25)
    exact (mul_le_mul_of_nonneg_left (bound i j) non).trans_eq (by ring)
  simp only [Fintype.sum_prod_type]
  have swap i : (∑ s,∑ j,∑ t,p i/5*bit (E (i,s) (j,t))*(q j/5))=∑ j,∑ s,∑ t,p i/5*bit (E (i,s) (j,t))*(q j/5) := sum_comm
  simp_rw [swap]
  have all := sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>block i j))
  simp only [←mul_sum] at all
  exact all.trans ((mul_le_mul_of_nonneg_left budget (by norm_num : (0:ℝ)≤2/5)).trans_eq (by norm_num))
end
end SparseHalfSuite.PentagonGluing
#print axioms SparseHalfSuite.PentagonGluing.independent_row_count
#print axioms SparseHalfSuite.PentagonGluing.interface_size
#print axioms SparseHalfSuite.PentagonGluing.crossing_mass

