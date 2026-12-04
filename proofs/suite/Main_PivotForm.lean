import Main_IntervalScan
open Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def squareForm {I : Type} [Fintype I] (A : M I) (x : V I) := ∑ i,∑ j,x i*A i j*x j
def localMatrix (n j : ℕ) (A : ℕ→ℕ→ℝ) (i k : Fin n) := A (j+i.val) (j+k.val)
def update {n : ℕ} (K : M (Fin (n+1))) (i j : Fin n) :=
  K i.succ j.succ-K i.succ 0/K 0 0*K 0 j.succ

def shearPrice {n : ℕ} (K : M (Fin (n+1))) : V (Fin n)→ₗ[ℝ]ℝ where
  toFun := fun t=>(∑ i,K 0 i.succ*t i)/K 0 0
  map_add' := by intro x y;simp [mul_add,sum_add_distrib,add_div]
  map_smul' := by intro c x;simp [mul_left_comm,←mul_sum,mul_div_assoc]

def shear {n : ℕ} (K : M (Fin (n+1))) (e : V (Fin n)≃ₗ[ℝ]V (Fin n)) :
    V (Fin (n+1))≃ₗ[ℝ]V (Fin (n+1)) where
  toFun := fun x=>Fin.cons (x 0+shearPrice K (Fin.tail x)) (e (Fin.tail x))
  invFun := fun y=>Fin.cons (y 0-shearPrice K (e.symm (Fin.tail y))) (e.symm (Fin.tail y))
  left_inv := by intro x;simp
  right_inv := by intro y;simp
  map_add' := by
    intro x y;have h : Fin.tail (x+y)=Fin.tail x+Fin.tail y := rfl
    ext i;refine Fin.cases ?_ (fun _=>?_) i <;> simp [h,add_add_add_comm]
  map_smul' := by
    intro c x;have h : Fin.tail (c • x)=c • Fin.tail x := rfl
    ext i;refine Fin.cases ?_ (fun _=>?_) i <;> simp [h,mul_add]

theorem quadratic_step {n : ℕ} (K : M (Fin (n+1))) (sy : symm K) (nz : K 0 0≠0) (x : V (Fin (n+1))) :
    squareForm K x=K 0 0*(x 0+shearPrice K (Fin.tail x))^2+squareForm (update K) (Fin.tail x) := by
  let v : V (Fin n) := Fin.tail x
  let r (i : Fin n) := K 0 i.succ
  let A (i j : Fin n) := K i.succ j.succ
  let h := ∑ i,r i*v i
  have raw : squareForm K x=K 0 0*(x 0)^2+2*x 0*h+squareForm A v := by
    unfold squareForm;conv_lhs=>rw [Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ (f:=fun j=>x 0*K 0 j*x j)]
    have split (i : Fin n) : (∑ j,x i.succ*K i.succ j*x j)=v i*r i*x 0+∑ j,v i*A i j*v j := by
      rw [Fin.sum_univ_succ,sy i.succ 0];rfl
    simp_rw [split];rw [sum_add_distrib]
    have first i : x 0*K 0 (Fin.succ i)*x (Fin.succ i)=x 0*(r i*v i) := by dsimp [r,v,Fin.tail];ring
    have second i : v i*r i*x 0=x 0*(r i*v i) := by ring
    simp_rw [first,second,←mul_sum];dsimp only [h];ring
  refine (raw.trans (scalar_congruence r A v (x 0) (K 0 0) nz)).trans ?_
  change _=K 0 0*(x 0+h/K 0 0)^2+_
  congr 1;unfold squareForm update;apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _;rw [sy i.succ 0]

theorem next_matrix (n j : ℕ) (A : ℕ→ℕ→ℝ) :
    update (localMatrix (n+1) j A)=localMatrix n (j+1) (lowerUpdate A j) := by
  funext a b;unfold localMatrix lowerUpdate update
  simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.quadratic_step
#print axioms SparseHalfSuite.ReplayBounds.next_matrix

