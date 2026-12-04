import Uniform_Halves
import R2_OddHalf
import Mathlib.Logic.Equiv.Fin.Rotate
open Finset R3Spectral
namespace SparseHalfSuite.Cycle
open Regular
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def adjacency (p : Equiv.Perm I) : M I :=
  fun i j=>(if j=p i then 1 else 0)+(if i=p j then 1 else 0)

omit [Fintype I] in
theorem symmetry (p : Equiv.Perm I) : symm (adjacency p) := fun i j=>by simp [adjacency,add_comm]
theorem costs (p : Equiv.Perm I) (f : V I) :
    energy (adjacency p) f=∑ i,f i*f (p i) := by
  have nbr i : row (adjacency p) f i=f (p i)+f (p.symm i) := by
    unfold row adjacency
    have eq (j : I) : i=p j ↔ j=p.symm i :=
      ⟨fun h=>p.injective (h.symm.trans (p.apply_symm_apply _).symm),fun h=>h ▸ (p.apply_symm_apply _).symm⟩
    simp [add_mul,ite_mul,sum_add_distrib,eq]
  have rev := Equiv.sum_comp p (fun i=>f i*f (p.symm i))
  have flip : (∑ i,f i*f (p.symm i))=∑ i,f i*f (p i) := by
    rw [←rev];simp [mul_comm]
  simp [energy,R4Rounding.cost,form,nbr,mul_add,sum_add_distrib,flip]

theorem odd_uniform_lower [Nonempty I] (p : Equiv.Perm I) (loop : ∀ i,p i≠i) (odd : Odd (Fintype.card I)) :
    1/(2*(orderR I)^2)≤beta (adjacency p) (uniform I) := by
  have diag i : adjacency p i i=0 := by simp [adjacency,Ne.symm (loop i)]
  have nonneg i j : 0≤adjacency p i j := by unfold adjacency;split_ifs <;> norm_num
  obtain ⟨r,cap,mass,one,ef⟩ := lattice_optimum (symmetry p) diag nonneg
  have witness : ∃ i,r i=1 := by
    by_contra! no
    have eq i : r i=2*(r i/2) := by have := cap i;have := no i;omega
    have total := sum_congr (s₁:=univ) rfl (fun i _=>eq i)
    rw [←mul_sum,mass] at total
    obtain ⟨k,hk⟩ := odd
    omega
  obtain ⟨v,hv⟩ := witness
  have unique i : R2Odd.extra (r i)=(if i=v then 1 else 0) := by
    by_cases h : i=v
    · simp [R2Odd.extra,h,hv]
    · simp [R2Odd.extra,h,show r i≠1 from fun e=>h (one i v e hv)]
  have count : (∑ i,R2Odd.extra (r i))=1 := by simp [unique]
  have only i : r i≠1 ∨ r (p i)≠1 := by
    by_cases h : r i=1
    · exact Or.inr (fun q=>loop i (one _ _ q h))
    · exact Or.inl h
  have localBill i := R2Odd.localCost (r i) (r (p i)) (cap i) (cap _) (only i)
  have aug := sum_le_sum (s:=univ) (fun i _=> localBill i)
  have digits : (∑ i,r (p i))=Fintype.card I := (Equiv.sum_comp p r).trans mass
  have extra : (∑ i,R2Odd.extra (r (p i)))=1 := (Equiv.sum_comp p (fun i=>R2Odd.extra (r i))).trans count
  simp only [sum_add_distrib,digits,extra,count,mass,sum_const,card_univ,nsmul_eq_mul] at aug
  have two : 2≤∑ i,r i*r (p i) := by
    change (Fintype.card I + 1 + Fintype.card I + 1 : ℕ) ≤ Fintype.card I*2 + ∑ i,r i*r (p i) at aug
    omega
  have realBill : (2:ℝ)≤∑ i,(r i:ℝ)*(r (p i):ℝ) := by exact_mod_cast two
  have n0 : 0<orderR I := by exact_mod_cast Fintype.card_pos
  rw [ef,costs]
  have e i : (r i:ℝ)/(2*orderR I)*((r (p i):ℝ)/(2*orderR I))=
      ((r i:ℝ)*(r (p i):ℝ))/(4*(orderR I)^2) := by ring
  rw [sum_congr rfl (fun i _=>e i)];simp only [div_eq_mul_inv,←sum_mul]
  have x := mul_le_mul_of_nonneg_right realBill (show 0≤(4*(orderR I)^2)⁻¹ by positivity)
  calc
    _ = 2*(4*(orderR I)^2)⁻¹ := by ring
    _ ≤ _ := x

end
end SparseHalfSuite.Cycle
#print axioms SparseHalfSuite.Cycle.symmetry
#print axioms SparseHalfSuite.Cycle.costs
#print axioms SparseHalfSuite.Cycle.odd_uniform_lower
