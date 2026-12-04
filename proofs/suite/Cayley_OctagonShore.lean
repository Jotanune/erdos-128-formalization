import Cayley_OctagonModes
open Finset R3Spectral
namespace SparseHalfSuite.Octagon
open Regular
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem phase_sum (θ : I→Fin 8) {m : ℕ} (same : ∀ t,(univ.filter (fun i=>θ i=t)).card=m)
    (g : Fin 8→ℝ) : (∑ i,g (θ i))=(m:ℝ)*∑ t,g t := by
  let term (i : I) (t : Fin 8) := if θ i=t then g t else 0
  have line i : (∑ t,term i t)=g (θ i) := by simp [term]
  have col t : (∑ i,term i t)=(m:ℝ)*g t := by
    simp [term,←sum_filter,same]
  rw [←sum_congr rfl (fun i _=>line i),sum_comm,mul_sum]
  exact sum_congr rfl (fun t _=>col t)

theorem shore_cost [Nonempty I] (A : M I) (sy : symm A) (N : I→Finset I) (d : ℝ)
    (rows : ∀ z : V I,∀ i,row A z i=∑ j∈N i,z j) (reg : ∀ i,row A (fun _=>1) i=d)
    (θ : I→Fin 8) (m : ℕ) (same : ∀ t,(univ.filter (fun i=>θ i=t)).card=m)
    (a b : ℝ) (mode1 : ∀ i,(∑ j∈N i,vertex (θ j))=((a-b*Real.sqrt 2:ℝ):ℂ)*vertex (θ i))
    (mode3 : ∀ i,(∑ j∈N i,(vertex (θ j))^3)=((a+b*Real.sqrt 2:ℝ):ℂ)*(vertex (θ i))^3) :
    ∃ z : V I,(∀ i,z i=1 ∨ z i= -1) ∧ (∑ i,z i)=0 ∧
      ∀ ε : ℝ,ε=1 ∨ ε= -1 →
        (fun i=>(1+ε*z i)/(2*orderR I))∈halves (uniform I) ∧
        energy A (fun i=>(1+ε*z i)/(2*orderR I))=(d+a-b)/(8*orderR I) := by
  let z i := sign8 (θ i)
  have size := phase_sum θ same (fun _=>1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_fin,Nat.cast_ofNat] at size
  change orderR I=(m:ℝ)*8 at size
  have balanced : (∑ i,z i)=0 := by rw [show (∑ i,z i)=_ from phase_sum θ same sign8,sum_halves.1,mul_zero]
  have signs i : z i=1 ∨ z i= -1 := by dsimp [z,sign8];split <;> simp
  have lo i : (∑ j∈N i,low (θ j))=(a-b*Real.sqrt 2)*low (θ i) := by
    simpa [low] using linear_coordinate N (fun j=>vertex (θ j)) mode1 1 (1+Real.sqrt 2) i
  have hi i : (∑ j∈N i,high (θ j))=(a+b*Real.sqrt 2)*high (θ i) := by
    simpa [high] using linear_coordinate N (fun j=>(vertex (θ j))^3) mode3 1 (Real.sqrt 2-1) i
  have eval i : row A z i=(a-b*Real.sqrt 2)*low (θ i)+(a+b*Real.sqrt 2)*high (θ i) := by
    rw [rows];simp only [z,signs_split,sum_add_distrib,lo,hi]
  have cross i : z i*row A z i=(a-b*Real.sqrt 2)*(z i*low (θ i))+(a+b*Real.sqrt 2)*(z i*high (θ i)) := by
    rw [eval];ring
  have en : form A z z=orderR I*(a-b) := by
    simp only [form,cross,sum_add_distrib,←mul_sum,z]
    rw [phase_sum θ same (fun t=>sign8 t*low t),phase_sum θ same (fun t=>sign8 t*high t),
      sum_halves.2.1,sum_halves.2.2,size]
    have w := conjugate_payment a b
    linear_combination 8*(m:ℝ)*w
  have pos : 0<orderR I := by exact_mod_cast Fintype.card_pos
  refine ⟨z,signs,balanced,?_⟩
  intro ε allowed
  let v i := ε*z i
  have signed i : v i=1 ∨ v i= -1 := by rcases allowed with l|l <;> rcases signs i with r|r <;> simp [v,l,r]
  have bal : (∑ i,v i)=0 := by simp [v,←mul_sum,balanced]
  have unit : ε^2=1 := by rcases allowed with h|h <;> simp [h]
  have enn : form A v v=form A z z := by
    have scalar : form A v v=ε^2*form A z z := by
      simp only [v,form,row,mul_sum];apply sum_congr rfl;intro i _
      apply sum_congr rfl;intro j _;ring
    rw [scalar,unit,one_mul]
  change (fun i=>(1+v i)/(2*orderR I))∈halves (uniform I) ∧ _
  refine ⟨⟨fun i=>?_,?_⟩,?_⟩
  · change 0≤(1+v i)/(2*orderR I) ∧ (1+v i)/(2*orderR I)≤uniform I i
    rcases signed i with h|h
    · rw [h];change 0≤(1+1)/(2*orderR I) ∧ (1+1)/(2*orderR I)≤1/orderR I
      constructor
      · positivity
      · apply le_of_eq;field_simp;ring
    · rw [h];simp [uniform,pos.le]
  · simp only [div_eq_mul_inv,←sum_mul,sum_add_distrib,bal,add_zero,sum_const,card_univ,nsmul_eq_mul,mul_one]
    change orderR I*(2*orderR I)⁻¹=1/2
    field_simp;ring
  · change energy A (fun i=>(1+v i)/(2*orderR I))=_
    rw [corner_energy sy reg bal,enn,en];field_simp;ring
end
end SparseHalfSuite.Octagon
#print axioms SparseHalfSuite.Octagon.phase_sum
#print axioms SparseHalfSuite.Octagon.shore_cost
