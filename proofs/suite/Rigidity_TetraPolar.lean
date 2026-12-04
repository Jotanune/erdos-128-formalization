import Rigidity_TetraBisect
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Tetra
noncomputable section
variable {I : Type} [Fintype I]

theorem row_mix (A : M I) (q : V (Fin 4)) (g : Fin 4→V I) (i : I) :
    row A (mix q g) i=∑ k,q k*row A (g k) i := by
  simp only [row,mix,mul_sum];rw [Finset.sum_comm]
  apply sum_congr rfl;intro k _;apply sum_congr rfl;intro j _;ring

theorem form_mix (A : M I) (q : V (Fin 4)) (f g : Fin 4→V I) :
    form A (mix q f) (mix q g)=∑ j,∑ k,q j*q k*form A (f j) (g k) := by
  have left (h : V I) : form A (mix q f) h=∑ j,q j*form A (f j) h := by
    simp only [form,mix,sum_mul,mul_sum];rw [Finset.sum_comm]
    apply sum_congr rfl;intro j _;apply sum_congr rfl;intro i _;ring
  have right (h : V I) : form A h (mix q g)=∑ k,q k*form A h (g k) := by
    unfold form;simp_rw [row_mix];simp only [mul_sum];rw [Finset.sum_comm]
    apply sum_congr rfl;intro k _;apply sum_congr rfl;intro i _;ring
  rw [left];simp_rw [right];simp only [mul_sum,mul_assoc]

theorem covered_by_profiles (A : M I) (w h : Fin 4→V I) (b : ℝ)
    (legal : ∀ k,h k∈halves (w k)) (polar : ∀ j k,form A (h j) (h k)≤2*b) : Covered A w b := by
  intro q prob
  have box : mix q h∈halves (mix q w) := by
    constructor
    · intro i
      exact ⟨sum_nonneg (fun k _=>mul_nonneg (prob.1 k) ((legal k).1 i).1),
        sum_le_sum (fun k _=>mul_le_mul_of_nonneg_left ((legal k).1 i).2 (prob.1 k))⟩
    · unfold mix;rw [Finset.sum_comm]
      simp_rw [←mul_sum,fun k=>(legal k).2];rw [←sum_mul,prob.2,one_mul]
  have estimate:=sum_le_sum (s:=univ) (fun j (_:j∈univ)=>sum_le_sum (s:=univ)
    (fun k (_:k∈univ)=>mul_le_mul_of_nonneg_left (polar j k) (mul_nonneg (prob.1 j) (prob.1 k))))
  have pay : (∑ j,∑ k,q j*q k*(2*b))=2*b := by
    simp_rw [←sum_mul,←mul_sum,prob.2,mul_one];rw [prob.2,one_mul]
  rw [pay,←form_mix] at estimate
  refine ⟨mix q h,box,?_⟩
  change form A (mix q h) (mix q h)/2≤b;linarith
end
end SparseHalfSuite.ChvatalModel.Tetra
#print axioms SparseHalfSuite.ChvatalModel.Tetra.row_mix
#print axioms SparseHalfSuite.ChvatalModel.Tetra.form_mix
#print axioms SparseHalfSuite.ChvatalModel.Tetra.covered_by_profiles
