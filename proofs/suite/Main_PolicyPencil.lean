import Main_PolicyOperator
open Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def anchored {n : ℕ} (u : V (Fin n)) : V (Fin (n+1)) := Fin.lastCases (-(∑ i,u i)) u

theorem anchored_values {n : ℕ} (u : V (Fin n)) :
    (∀ i,anchored u i.castSucc=u i) ∧ anchored u (Fin.last n)=-(∑ i,u i) := by
  simp [anchored]

theorem anchored_zero {n : ℕ} (u : V (Fin n)) : (∑ i,anchored u i)=0 := by
  rw [Fin.sum_univ_castSucc];simp [(anchored_values u).1,(anchored_values u).2]

theorem anchored_spans {n : ℕ} (v : V (Fin (n+1))) (mass : (∑ i,v i)=0) :
    anchored (fun i=>v i.castSucc)=v := by
  rw [Fin.sum_univ_castSucc] at mass
  funext k;refine Fin.lastCases ?_ (fun i=>?_) k
  · rw [(anchored_values _).2];linarith
  · exact (anchored_values _).1 i

def stiffness {n : ℕ} (A : M (Fin (n+1))) (i j : Fin n) :=
  A i.castSucc j.castSucc-A (Fin.last n) j.castSucc-A i.castSucc (Fin.last n)

def massPencil {n : ℕ} (d : V (Fin (n+1))) (i j : Fin n) :=
  (if i=j then (d i.castSucc)⁻¹ else 0)+(d (Fin.last n))⁻¹

theorem anchored_image {n : ℕ} (A : M (Fin (n+1))) (v : V (Fin n)) (k : Fin (n+1)) :
    image A (anchored v) k=∑ j,(A k j.castSucc-A k (Fin.last n))*v j := by
  unfold image;rw [Fin.sum_univ_castSucc]
  simp only [(anchored_values v).1,(anchored_values v).2,sub_mul,sum_sub_distrib,mul_neg,←mul_sum]
  ring

theorem coordinates_stiffness {n : ℕ} (A : M (Fin (n+1))) (diag : A (Fin.last n) (Fin.last n)=0) (u v : V (Fin n)) :
    (∑ i,anchored u i*image A (anchored v) i)=∑ i,u i*image (stiffness A) v i := by
  rw [Fin.sum_univ_castSucc];simp only [(anchored_values u).1,(anchored_values u).2,neg_mul,←sub_eq_add_neg]
  rw [sum_mul,←sum_sub_distrib];apply sum_congr rfl;intro i _
  rw [←mul_sub,anchored_image,anchored_image,←sum_sub_distrib]
  congr 1;apply sum_congr rfl;intro j _
  unfold stiffness;rw [diag];ring

theorem coordinates_metric {n : ℕ} (d : V (Fin (n+1))) (u v : V (Fin n)) :
    metric d (anchored u) (anchored v)=∑ i,u i*image (massPencil d) v i := by
  have item (i : Fin n) : image (massPencil d) v i=(d i.castSucc)⁻¹*v i+(d (Fin.last n))⁻¹*(∑ j,v j) := by
    unfold image massPencil;simp only [add_mul,sum_add_distrib,ite_mul,zero_mul,←mul_sum]
    simp
  unfold metric;rw [Fin.sum_univ_castSucc]
  simp only [(anchored_values u).1,(anchored_values u).2,(anchored_values v).1,(anchored_values v).2,neg_mul_neg,item,mul_add,sum_add_distrib,←sum_mul]
  simp only [div_eq_mul_inv]
  congr 1
  · apply sum_congr rfl;intro i _;ring
  · ring

theorem shifted_pencil {n : ℕ} (A : M (Fin (n+1))) (diag : A (Fin.last n) (Fin.last n)=0)
    (d : V (Fin (n+1))) (positive : ∀ i,0<d i) (x : V (Fin n)) (α : ℝ) :
    metric d (anchored x) (constrained A d (anchored x))-α*metric d (anchored x) (anchored x)=
      ∑ i,x i*image (fun i j=>stiffness A i j-α*massPencil d i j) x i := by
  rw [metric_constrained _ _ _ _ positive (anchored_zero x),coordinates_stiffness _ diag,coordinates_metric,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl;intro i _;unfold image;simp only [sub_mul,sum_sub_distrib,mul_sub,mul_assoc,←mul_sum];ring
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.anchored_values
#print axioms SparseHalfSuite.ReplayBounds.anchored_zero
#print axioms SparseHalfSuite.ReplayBounds.anchored_spans
#print axioms SparseHalfSuite.ReplayBounds.anchored_image
#print axioms SparseHalfSuite.ReplayBounds.coordinates_stiffness
#print axioms SparseHalfSuite.ReplayBounds.coordinates_metric
#print axioms SparseHalfSuite.ReplayBounds.shifted_pencil

